"""Observe only PIDs recorded by the POSIX subprocess tests."""

from __future__ import annotations

import os
import sys
import time
from pathlib import Path


def _exists(pid: int) -> bool:
    # Signal zero delivers no signal. Permission and other errors must surface.
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def process_running(pid: int) -> bool:
    """Treat a present PID as live unless the kernel identifies a zombie."""
    if type(pid) is not int or pid <= 0:
        raise ValueError("expected a positive PID")
    if os.name != "posix":
        raise NotImplementedError("signal zero requires POSIX")

    if not _exists(pid):
        return False
    if sys.platform != "linux":
        return True

    try:
        stat = Path(f"/proc/{pid}/stat").read_bytes()
    except (FileNotFoundError, ProcessLookupError):
        # The process may have exited, or procfs may be unavailable.
        return _exists(pid)

    # Linux keeps zombies visible until reaped. The name can contain ") ".
    _, separator, fields = stat.rpartition(b") ")
    if not separator or fields[1:2] != b" ":
        raise ValueError(f"invalid process state for PID {pid}")
    return fields[:1] != b"Z"


def assert_stopped(
    *pids: int, deadline: float, interval: float = 0.01, wait: bool = False
) -> None:
    """Allow the system reaper to collect orphans within one shared deadline."""
    if not pids:
        raise ValueError("expected at least one recorded PID")
    # When procfs can distinguish zombies, preserve the original immediate
    # assertion. Other platforms may still have an unreaped child. Only the
    # tests that previously polled for exit opt into waiting on Linux.
    if sys.platform == "linux" and not wait:
        running = tuple(pid for pid in pids if process_running(pid))
        if running:
            raise AssertionError(f"test-owned PIDs still running: {running}")
        return
    pending = pids
    while time.monotonic() < deadline:
        pending = tuple(pid for pid in pending if process_running(pid))
        if not pending:
            return
        time.sleep(min(interval, max(0.0, deadline - time.monotonic())))
    raise AssertionError(f"test-owned PIDs still running: {pending}")


def sleeper_code(stop: Path, seconds: int) -> str:
    """Keep the fixture alive until its test requests cleanup or the cap expires."""
    return (
        f"stop = Path({str(stop)!r})\n"
        f"end = time.monotonic() + {seconds}\n"
        "while time.monotonic() < end and not stop.exists():\n"
        "    time.sleep(0.02)\n"
    )
