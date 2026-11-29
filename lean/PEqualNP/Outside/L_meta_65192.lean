import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65192

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.or, [19, 15]⟩, ⟨GateOp.or, [21, 18]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444006 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65192

theorem PEqualNP.Outside.L_meta_65192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444006 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65192.witness, PEqualNP.Outside.L_meta_65192.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65192.witness_represents⟩
