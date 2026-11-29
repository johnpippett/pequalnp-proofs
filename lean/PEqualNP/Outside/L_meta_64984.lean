import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64984

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.or, [17, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333159 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64984

theorem PEqualNP.Outside.L_meta_64984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333159 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64984.witness, PEqualNP.Outside.L_meta_64984.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64984.witness_represents⟩
