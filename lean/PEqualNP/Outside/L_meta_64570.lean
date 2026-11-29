import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64570

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294022 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64570

theorem PEqualNP.Outside.L_meta_64570 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294022 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64570.witness, PEqualNP.Outside.L_meta_64570.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64570.witness_represents⟩
