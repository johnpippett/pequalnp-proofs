import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64500

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [8, 8]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.and, [16, 21]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290851 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64500

theorem PEqualNP.Outside.L_meta_64500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290851 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64500.witness, PEqualNP.Outside.L_meta_64500.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64500.witness_represents⟩
