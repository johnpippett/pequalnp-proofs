import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64544

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.and, [7, 7]⟩, ⟨GateOp.or, [20, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292963 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64544

theorem PEqualNP.Outside.L_meta_64544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292963 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64544.witness, PEqualNP.Outside.L_meta_64544.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64544.witness_represents⟩
