import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62510

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [14, 16]⟩], 17⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9635872 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62510

theorem PEqualNP.Outside.L_meta_62510 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9635872 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62510.witness, PEqualNP.Outside.L_meta_62510.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62510.witness_represents⟩
