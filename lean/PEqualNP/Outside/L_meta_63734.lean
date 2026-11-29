import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63734

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [13, 0]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 15]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228577 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63734

theorem PEqualNP.Outside.L_meta_63734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16228577 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63734.witness, PEqualNP.Outside.L_meta_63734.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63734.witness_represents⟩
