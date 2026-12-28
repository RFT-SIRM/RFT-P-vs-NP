.PHONY: check python-check lean-check

check: python-check lean-check

python-check:
	python scripts/check_project.py
	python -m unittest discover -s tests -v

lean-check:
	lake build RFTPvsNP
	lake env lean RFTPvsNP/AxiomAudit.lean
