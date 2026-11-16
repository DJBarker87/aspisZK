#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
set -eu
W=/home/dombarker/project-offloads/future-version-20261111
python3 "$W/x20/scripts/elab_plant.py"
python3 "$W/x20/scripts/axioms.py" > "$W/x20/g-axioms.txt"
