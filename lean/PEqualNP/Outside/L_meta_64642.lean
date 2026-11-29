import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64642

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299106 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64642

theorem PEqualNP.Outside.L_meta_64642 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299106 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64642.witness, PEqualNP.Outside.L_meta_64642.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64642.witness_represents⟩
