import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65360

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [15, 7]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.and, [16, 20]⟩, ⟨GateOp.or, [18, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449317 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65360

theorem PEqualNP.Outside.L_meta_65360 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449317 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65360.witness, PEqualNP.Outside.L_meta_65360.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65360.witness_represents⟩
