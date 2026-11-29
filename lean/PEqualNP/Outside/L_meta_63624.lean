import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63624

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [10, 1]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096480 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63624

theorem PEqualNP.Outside.L_meta_63624 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096480 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63624.witness, PEqualNP.Outside.L_meta_63624.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63624.witness_represents⟩
