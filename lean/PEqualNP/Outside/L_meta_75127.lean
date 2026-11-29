import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75127

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [12, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013217 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75127

theorem PEqualNP.Outside.L_meta_75127 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013217 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75127.witness, PEqualNP.Outside.L_meta_75127.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75127.witness_represents⟩
