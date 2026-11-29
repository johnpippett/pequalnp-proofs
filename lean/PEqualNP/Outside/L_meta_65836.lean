import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65836

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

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
