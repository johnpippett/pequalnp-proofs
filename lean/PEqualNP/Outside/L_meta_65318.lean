import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65318

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [21, 17]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447276 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65318

theorem PEqualNP.Outside.L_meta_65318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447276 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65318.witness, PEqualNP.Outside.L_meta_65318.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65318.witness_represents⟩
