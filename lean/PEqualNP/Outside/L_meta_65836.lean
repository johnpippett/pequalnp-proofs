import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65836

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419716 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65836

theorem PEqualNP.Outside.L_meta_65836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419716 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65836.witness, PEqualNP.Outside.L_meta_65836.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65836.witness_represents⟩
