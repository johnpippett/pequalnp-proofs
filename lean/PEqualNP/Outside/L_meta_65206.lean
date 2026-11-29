import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65206

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [6, 17]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.and, [15, 19]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444929 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65206

theorem PEqualNP.Outside.L_meta_65206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444929 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65206.witness, PEqualNP.Outside.L_meta_65206.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65206.witness_represents⟩
