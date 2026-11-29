import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64550

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.and, [21, 17]⟩, ⟨GateOp.or, [20, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293923 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64550

theorem PEqualNP.Outside.L_meta_64550 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18293923 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64550.witness, PEqualNP.Outside.L_meta_64550.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64550.witness_represents⟩
