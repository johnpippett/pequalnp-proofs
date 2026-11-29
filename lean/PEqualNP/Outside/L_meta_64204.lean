import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64204

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129090 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64204

theorem PEqualNP.Outside.L_meta_64204 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18129090 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64204.witness, PEqualNP.Outside.L_meta_64204.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64204.witness_represents⟩
