# CertiRocq is built with dune (see dune-project); these targets are shortcuts.

.PHONY: all compiler voreader-deps plugin-compcert install test clean

all:
	dune build --display=short

# The compiler part of theories/, the plugins and the runtime, without the proofs
compiler:
	dune build @@compiler --display=short

# What the scripts of bootstrap/voreader load, without the proofs: the compiler, the
# bootstrapped compiler and the theories of the .vo reader (bootstrap/voreader/dune)
voreader-deps:
	dune build @bootstrap/voreader/deps --display=short

# The plugin with CompCert's Clight-to-Asm backend (needs submodules/CompCert)
plugin-compcert:
	COMPCERT_BACKEND=1 dune build --display=short plugins

install:
	dune install

# The tests under tests/ and those of the bootstrapped compiler and checker, which use
# the plugins from the build directory, without installing them
test:
	dune test --display=short

clean:
	dune clean
