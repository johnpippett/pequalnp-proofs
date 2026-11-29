import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65220

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.or, [19, 18]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [22, 21]⟩, ⟨GateOp.or, [20, 23]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444963 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65220

theorem PEqualNP.Outside.L_meta_65220 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19444963 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65220.witness, PEqualNP.Outside.L_meta_65220.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65220.witness_represents⟩
