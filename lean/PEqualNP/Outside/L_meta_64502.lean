import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64502

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.and, [18, 16]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290881 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64502

theorem PEqualNP.Outside.L_meta_64502 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18290881 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64502.witness, PEqualNP.Outside.L_meta_64502.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64502.witness_represents⟩
