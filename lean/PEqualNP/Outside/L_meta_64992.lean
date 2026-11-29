import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64992

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366915 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64992

theorem PEqualNP.Outside.L_meta_64992 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366915 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64992.witness, PEqualNP.Outside.L_meta_64992.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64992.witness_represents⟩
