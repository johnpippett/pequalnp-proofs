import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65794

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395428 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65794

theorem PEqualNP.Outside.L_meta_65794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395428 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65794.witness, PEqualNP.Outside.L_meta_65794.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65794.witness_represents⟩
