import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65954

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426980 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65954

theorem PEqualNP.Outside.L_meta_65954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20426980 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65954.witness, PEqualNP.Outside.L_meta_65954.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65954.witness_represents⟩
