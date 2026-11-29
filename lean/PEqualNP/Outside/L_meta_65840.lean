import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65840

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.and, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419746 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65840

theorem PEqualNP.Outside.L_meta_65840 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419746 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65840.witness, PEqualNP.Outside.L_meta_65840.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65840.witness_represents⟩
