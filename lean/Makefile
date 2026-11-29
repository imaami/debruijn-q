LAKE ?= lake

.PHONY: check cache replay

check:
	$(LAKE) build

# Fetch just the pinned Mathlib modules imported by this project and their dependencies.
cache:
	$(LAKE) exe cache get $(sort $(shell sed -n 's/^import \(Mathlib\.[[:alnum:]_.]*\)$$/\1/p' DeBruijn/*.lean))

# Recheck project declarations in fresh checker processes. A prefix argument
# to leanchecker would load all matching modules at once.
replay: check
	@for file in DeBruijn/*.lean; do \
		name=$${file##*/}; \
		$(LAKE) env leanchecker "DeBruijn.$${name%.lean}" || exit $$?; \
	done
	@printf '%s\n' 'import LeanChecker' '#eval replayFromImports `DeBruijn' | $(LAKE) env lean --stdin
