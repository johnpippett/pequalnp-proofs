import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64466

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [18, 9]⟩, ⟨GateOp.and, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18287681 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64466

theorem PEqualNP.Outside.L_meta_64466 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18287681 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64466.witness, PEqualNP.Outside.L_meta_64466.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64466.witness_represents⟩
