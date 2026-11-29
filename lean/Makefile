LAKE ?= lake

.PHONY: check cache

check:
	$(LAKE) build

# Fetch just the pinned Mathlib modules imported by this project and their dependencies.
cache:
	$(LAKE) exe cache get $(sort $(shell sed -n 's/^import \(Mathlib\.[[:alnum:]_.]*\)$$/\1/p' DeBruijn/*.lean))
