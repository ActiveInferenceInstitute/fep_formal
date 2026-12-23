"""gauss — SQLite-backed session store and formalization orchestrator.

Provides the local session database, the orchestrator that binds the LLM and
verification layers, and their result types. It does not import or invoke the
former upstream OpenGauss CLI.

Public API
----------
    OpenGaussClient       — SQLite database client for topics/turns/logs
    SessionRecord         — data structure for an open session
    GaussRunner           — orchestrator running topics through LLM then Lean
    TopicRunResult        — outcome of a formalization run
"""

from fep_formal.gauss.client import OpenGaussClient, SessionRecord
from fep_formal.gauss.runner import GaussRunner, TopicRunResult

__all__ = [
    "GaussRunner",
    "OpenGaussClient",
    "SessionRecord",
    "TopicRunResult",
]
