import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63766

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [11, 11]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [16, 2]⟩, ⟨GateOp.or, [4, 17]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [19, 3]⟩, ⟨GateOp.and, [14, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231648 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63766

theorem PEqualNP.Outside.L_meta_63766 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231648 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63766.witness, PEqualNP.Outside.L_meta_63766.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63766.witness_represents⟩
