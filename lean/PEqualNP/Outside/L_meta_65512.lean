import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65512

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20357383 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65512

theorem PEqualNP.Outside.L_meta_65512 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20357383 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65512.witness, PEqualNP.Outside.L_meta_65512.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65512.witness_represents⟩
