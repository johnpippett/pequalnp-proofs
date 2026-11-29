import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65368

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 11]⟩, ⟨GateOp.and, [13, 18]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449326 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65368

theorem PEqualNP.Outside.L_meta_65368 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449326 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65368.witness, PEqualNP.Outside.L_meta_65368.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65368.witness_represents⟩
