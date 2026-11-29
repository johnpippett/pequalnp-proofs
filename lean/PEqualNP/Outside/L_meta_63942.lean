import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63942

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.and, [16, 3]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144865 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63942

theorem PEqualNP.Outside.L_meta_63942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144865 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63942.witness, PEqualNP.Outside.L_meta_63942.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63942.witness_represents⟩
