- **Added:**
  :n:`-command-relative-locations` option of :n:`rocq compile`, under which
  the source locations of each command are counted from the start of that
  command. Editing text between commands, such as comments, blank lines or
  the length of an earlier proof, then leaves the library segment of the
  ``.vo`` file unchanged for the later declarations, so that build systems
  that compare outputs can skip recompiling the files that require it.
  Errors, warnings and ``.glob`` files still give positions in the file;
  locations read back from a library compiled with the option, such as the
  one shown by :cmd:`About`, are counted from the start of their command
  (`#22973 <https://github.com/rocq-prover/rocq/pull/22973>`_,
  fixes `#22826 <https://github.com/rocq-prover/rocq/issues/22826>`_,
  by Konstantin Andreyev).
