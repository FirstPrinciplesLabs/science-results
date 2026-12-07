import csv
import io
import json
import numpy as np
from scipy.integrate import solve_ivp
import theo

# Collapse is detected at a positive cutoff, avoiding the singularity at a=0.
A_COLLAPSE = 1.0e-3
T_END = 6.0
RTOL = 2.0e-13
ATOL = 1.0e-14
MAX_STEP = 0.025


def first_integral(a, v, k):
    return v**2 - a**2 + 1.0 - k / a**2


def run_case(k):
    def rhs(t, y):
        a, v = y
        return [v, a - k / a**3]

    def bounce(t, y):
        return y[1]

    bounce.direction = 1
    bounce.terminal = False

    def collapse(t, y):
        return y[0] - A_COLLAPSE

    collapse.direction = -1
    collapse.terminal = True

    initial_state = [2.0, -np.sqrt(3.0 + k / 4.0)]
    sol = solve_ivp(
        rhs, (0.0, T_END), initial_state,
        method='DOP853', rtol=RTOL, atol=ATOL,
        max_step=MAX_STEP, dense_output=True,
        events=(bounce, collapse)
    )
    if not sol.success:
        raise RuntimeError(f'Integration failed for k={k}: {sol.message}')

    # Include accepted solver nodes, a dense time grid, and exact event times.
    # Conservation statistics are sampled diagnostics, not rigorous error bounds.
    times = np.unique(np.concatenate([
        sol.t, np.linspace(0.0, sol.t[-1], 12001),
        sol.t_events[0], sol.t_events[1]
    ]))
    a, v = sol.sol(times)
    residual = first_integral(a, v, k)
    initial_residual = float(first_integral(*initial_state, k))
    drift = residual - initial_residual
    scale = v**2 + a**2 + 1.0 + k / a**2
    scaled_residual = np.abs(residual) / scale

    events = []
    for name, event_times, event_states in zip(
        ('bounce', 'collapse_cutoff'), sol.t_events, sol.y_events
    ):
        for t_event, state in zip(event_times, event_states):
            ae, ve = map(float, state)
            events.append({
                'type': name,
                't': float(t_event),
                'a': ae,
                'a_prime': ve,
                'a_double_prime': float(ae - k / ae**3),
                'first_integral_residual': float(first_integral(ae, ve, k))
            })
    events.sort(key=lambda event: event['t'])

    af, vf = map(float, sol.y[:, -1])
    if len(sol.t_events[1]):
        behavior = (
            'Contracts to the positive collapse cutoff without a bounce; '
            'the integration stops before the singularity a=0. '
            'This is the collapsing branch, not a numerical evaluation at zero.'
        )
    elif len(sol.t_events[0]) and vf > 0:
        behavior = 'Bounces at positive a and subsequently expands through the final integration time.'
    else:
        behavior = 'No classified terminal behavior; inspect the recorded state and events.'

    report = {
        'k': k,
        'threshold_side': 'below 1/4' if k < 0.25 else 'above 1/4',
        'initial_state': {'a': initial_state[0], 'a_prime': float(initial_state[1])},
        'events': events,
        'final_state': {
            't': float(sol.t[-1]), 'a': af, 'a_prime': vf,
            'first_integral_residual': float(first_integral(af, vf, k))
        },
        'behavior': behavior,
        'conservation': {
            'initial_residual': initial_residual,
            'maximum_absolute_residual': float(np.max(np.abs(residual))),
            'maximum_absolute_drift_from_initial': float(np.max(np.abs(drift))),
            'maximum_scaled_residual': float(np.max(scaled_residual)),
            'time_of_maximum_absolute_residual': float(times[np.argmax(np.abs(residual))]),
            'sample_count': len(times)
        },
        'solver': {'success': bool(sol.success), 'message': sol.message, 'rhs_evaluations': sol.nfev}
    }

    buffer = io.StringIO()
    writer = csv.writer(buffer)
    writer.writerow(['t', 'a', 'a_prime', 'first_integral_residual',
                     'drift_from_initial', 'scaled_absolute_residual'])
    writer.writerows(zip(times, a, v, residual, drift, scaled_residual))
    tag = f'{k:.2f}'.replace('.', 'p')
    theo.save_artifact(f'friedmann_trajectory_k_{tag}.csv', buffer.getvalue())
    return report


reports = [run_case(k) for k in (0.16, 0.36)]
metadata = {
    'equation': "a'' = a - k/a^3; integrated as (a, v)' = (v, a-k/a^3)",
    'first_integral': "C = a'^2 - a^2 + 1 - k/a^2; exact initial C = 0",
    'settings': {
        'method': 'DOP853', 'rtol': RTOL, 'atol': ATOL,
        'max_step': MAX_STEP, 'requested_final_time': T_END,
        'collapse_cutoff': A_COLLAPSE
    },
    'cases': reports
}
theo.save_artifact('friedmann_event_and_conservation_report.json',
                   json.dumps(metadata, indent=2, allow_nan=False))

lines = [
    'Second-order Friedmann dynamics',
    'Integrated a_dot=v and v_dot=a-k/a^3, not the first-order Friedmann equation.',
    f'DOP853: rtol={RTOL:g}, atol={ATOL:g}, max_step={MAX_STEP:g}.',
    f'Bounce event: v=0, upward crossing. Collapse event: a={A_COLLAPSE:g}, downward crossing.',
    'The bounce is nonterminal so subsequent expansion is also integrated.',
    'The collapse cutoff is terminal: no integration through a=0 is attempted.',
    '',
    'Conservation diagnostic: C=v^2-a^2+1-k/a^2, with exact initial C=0.',
    'Scaled residual is |C|/(v^2+a^2+1+k/a^2).',
    'Both absolute and scaled residuals are reported because subtraction of large',
    'terms can amplify absolute cancellation errors near collapse or during expansion.',
    'Statistics include accepted solver nodes, event times, and 12001 uniform-time samples.',
    ''
]
for report in reports:
    lines.append(f"k={report['k']:.2f} ({report['threshold_side']})")
    for event in report['events']:
        lines.append(
            f"  {event['type']}: t={event['t']:.12g}, a={event['a']:.12g}, "
            f"a'={event['a_prime']:.12g}, a''={event['a_double_prime']:.12g}, "
            f"C={event['first_integral_residual']:.6e}"
        )
    if not report['events']:
        lines.append('  No events detected.')
    final = report['final_state']
    lines.append(f"  Final: t={final['t']:.12g}, a={final['a']:.12g}, a'={final['a_prime']:.12g}")
    lines.append('  ' + report['behavior'])
    c = report['conservation']
    lines.append(f"  Initial C: {c['initial_residual']:.6e}")
    lines.append(f"  Maximum |C|: {c['maximum_absolute_residual']:.6e}")
    lines.append(f"  Maximum |C-C(0)|: {c['maximum_absolute_drift_from_initial']:.6e}")
    lines.append(f"  Maximum scaled |C|: {c['maximum_scaled_residual']:.6e}")
    lines.append('')

report_text = '\n'.join(lines)
theo.save_artifact('friedmann_dynamics_summary.txt', report_text)

# Save the equation/result asset as raw display-math LaTeX only.
latex = r'''\begin{gathered}
\dot a=v,\qquad \dot v=a-\frac{k}{a^3},\qquad
 a(0)=2,\quad v(0)=-\sqrt{3+\frac{k}{4}},\\
C=v^2-a^2+1-\frac{k}{a^2},\qquad C(0)=0,\\
\begin{array}{c|c|r|r|r}
k & \mathrm{event} & t & a & v \\ \hline
'''
for report in reports:
    for event in report['events']:
        label = r'\mathrm{bounce}' if event['type'] == 'bounce' else r'\mathrm{collapse\ cutoff}'
        latex += (
            f"{report['k']:.2f} & {label} & {event['t']:.10g} & "
            f"{event['a']:.10g} & {event['a_prime']:.10g}" + r' \\' + '\n'
        )
latex += r'\end{array}\end{gathered}'
theo.save_artifact('friedmann_equations_and_event_values.tex', latex)
print(report_text)