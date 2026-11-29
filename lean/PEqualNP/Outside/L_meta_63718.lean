import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63718

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.or, [19, 17]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227459 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63718

theorem PEqualNP.Outside.L_meta_63718 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227459 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63718.witness, PEqualNP.Outside.L_meta_63718.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63718.witness_represents⟩
