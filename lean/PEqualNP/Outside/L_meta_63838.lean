import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63838

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [19, 10]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046625 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63838

theorem PEqualNP.Outside.L_meta_63838 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046625 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63838.witness, PEqualNP.Outside.L_meta_63838.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63838.witness_represents⟩
