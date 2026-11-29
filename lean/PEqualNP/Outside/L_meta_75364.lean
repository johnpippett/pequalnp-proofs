import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75364

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [18, 10]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75364

theorem PEqualNP.Outside.L_meta_75364 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33545711 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75364.witness, PEqualNP.Outside.L_meta_75364.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75364.witness_represents⟩
