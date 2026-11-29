import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64082

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312997 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64082

theorem PEqualNP.Outside.L_meta_64082 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312997 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64082.witness, PEqualNP.Outside.L_meta_64082.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64082.witness_represents⟩
