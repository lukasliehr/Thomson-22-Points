"""Write checked angular lower polynomials for a later labelled comparison."""
from pathlib import Path
import json
import sys
import support
from theta_support import verify

data=verify(support.prices())
Path(sys.argv[1]).write_text(json.dumps(data))
