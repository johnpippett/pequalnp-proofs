import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62990

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768930 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62990

theorem PEqualNP.Outside.L_meta_62990 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768930 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62990.witness, PEqualNP.Outside.L_meta_62990.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62990.witness_represents⟩
