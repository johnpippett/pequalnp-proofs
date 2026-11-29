import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65362

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [20, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449318 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65362

theorem PEqualNP.Outside.L_meta_65362 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449318 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65362.witness, PEqualNP.Outside.L_meta_65362.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65362.witness_represents⟩
