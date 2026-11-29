import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64046

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [16, 1]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284583 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64046

theorem PEqualNP.Outside.L_meta_64046 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284583 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64046.witness, PEqualNP.Outside.L_meta_64046.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64046.witness_represents⟩
