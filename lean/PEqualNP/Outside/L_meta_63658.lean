import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63658

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [16, 0]⟩, ⟨GateOp.and, [6, 14]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [17, 21]⟩, ⟨GateOp.and, [23, 0]⟩, ⟨GateOp.or, [23, 20]⟩], 25⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63658

theorem PEqualNP.Outside.L_meta_63658 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63658.witness, PEqualNP.Outside.L_meta_63658.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63658.witness_represents⟩
