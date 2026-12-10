import OMAStatements.S_mo_375622

open OMA.S_mo_375622

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375622.main) := by
  intro h
  have hb := (h (Equiv.Perm (Fin 3)) (Equiv.swap 1 2) (Equiv.swap 0 1)
    (Equiv.swap 1 2) 1).1
  have hc := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hb
  revert hc
  decide
