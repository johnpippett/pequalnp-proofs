import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64982

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333158 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64982

theorem PEqualNP.Outside.L_meta_64982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333158 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64982.witness, PEqualNP.Outside.L_meta_64982.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64982.witness_represents⟩
