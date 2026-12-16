"""Run the untrusted third-stage search with the prescribed count constraint."""
import runpy
from pathlib import Path
import full
from branch import Branch

full.Full = Branch
runpy.run_path(str(Path(__file__).resolve().parents[1] / 'third/fhl.py'), run_name='__main__')
