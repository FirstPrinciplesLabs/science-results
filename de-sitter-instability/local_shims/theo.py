"""Local file-saving adapter for the exported scripts; no Theo service needed."""

from pathlib import Path


def save_artifact(name, content):
    """Write an artifact relative to the current run directory."""
    path = Path(name)
    if isinstance(content, bytes):
        path.write_bytes(content)
    else:
        path.write_text(str(content), encoding="utf-8")
