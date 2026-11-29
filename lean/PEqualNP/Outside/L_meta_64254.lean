import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64254

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160737 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64254

theorem PEqualNP.Outside.L_meta_64254 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160737 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64254.witness, PEqualNP.Outside.L_meta_64254.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64254.witness_represents⟩
