import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64942

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [17, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332898 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64942

theorem PEqualNP.Outside.L_meta_64942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332898 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64942.witness, PEqualNP.Outside.L_meta_64942.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64942.witness_represents⟩
