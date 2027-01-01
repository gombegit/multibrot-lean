/-
The literal raw source registry, independent of almost periodic
measured test classification. The open time subtype is exactly the
one used by the proper-homotopy path APIs.
-/
module
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.PrimitiveCanonicalProperClass
public import GeneralMultibrot.CanonicalPhysicalEnds
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualALSewnLiteralBorel
set_option maxHeartbeats 1000000
set_option Elab.async false
local notation "OpenTime" => (Ioo (0:ℝ) 1 : Type)

-- The same discrete measurable space as the actual and pseudo raw
-- end registries. Local instances preserve definal equality without
-- exporting competing global instance names.
local instance literalOptionFinMeasurableSpace (n:ℕ):MeasurableSpace (Option (Fin n)):=⊤
local instance literalOptionFinMeasurableSingleton (n:ℕ):MeasurableSingletonClass (Option (Fin n)):=⟨fun _=>trivial⟩

variable {Λ:Type}[MeasurableSpace Λ]{m n:ℕ}{X:Set ℂ}
variable {Ns:Option (Fin n)→Filter ℂ}{Ps:Option (Fin n)→ℂ→ℂ}{hs:Option (Fin n)→ℝ}
variable (Hs:Sys X Ns Ps hs)(Ls:LowSystem Hs)
variable (Ω:Fin m→Set (ℝ×ℝ))(φ:∀j,C(Ω j,X))

/-- Literal raw contact registry. Each free interval is the genuine
same affine part of the actual joint analytic lift. Only elementary
readouts and their Borel properties are fields. -/
structure RawRegistry where
  idx:Λ→Fin m
  x:Λ→ℝ
  t:ℕ→Λ→ℝ
  e:ℕ→Λ→Option (Fin n)
  free:ℕ→Set Λ
  idxMeas:Measurable idx
  xMeas:Measurable x
  tMeas:∀k,Measurable (t k)
  eMeas:∀k,Measurable (e k)
  freeMeas:∀k,MeasurableSet (free k)
  gap:∀(k:ℕ)(ℓ:Λ), ℓ∈free k → OpenTime → X
  proper:∀(k:ℕ)(ℓ:Λ)(hk:ℓ∈free k), IsProperMap (gap k ℓ hk)
  start:∀(k:ℕ)(ℓ:Λ)(hk:ℓ∈free k), ∃r>0, ∀(u:OpenTime), (u:ℝ)<r → gap k ℓ hk u∈O Hs Ls (e k ℓ)
  finish:∀(k:ℕ)(ℓ:Λ)(hk:ℓ∈free k), ∃r>0, ∀(u:OpenTime), 1-r<(u:ℝ) → gap k ℓ hk u∈O Hs Ls (e (k+1) ℓ)
  coord:∀(k:ℕ)(ℓ:Λ)(hk:ℓ∈free k)(u:OpenTime),
    ∃z:(x ℓ,t k ℓ+(u:ℝ)*(t (k+1) ℓ-t k ℓ))∈Ω (idx ℓ),
      φ (idx ℓ) ⟨_,z⟩=gap k ℓ hk u

  trivBorel:∀k,MeasurableSet {ℓ:Λ|∃hk:ℓ∈free k,PTriv (gap k ℓ hk)}
  markedBorel:∀{p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L:LowSystem H)(Ex:EndExhaustion (U:=U) (K:=K) P h)
    (q:X→physicalDomain U K),IsProperMap q→∀(k:ℕ)(a:Arc P h),
    MeasurableSet {ℓ:Λ|∃hk:ℓ∈free k,∃B:MarkedPath (Y:=physicalDomain U K) a,
      B.path=q∘gap k ℓ hk}

variable (D:RawRegistry (Λ:=Λ) Hs Ls Ω φ)
variable (hX:IsOpen X)(hΩ:∀j,IsOpen (Ω j))
variable (hCompact:∀C:Set X,IsCompact C→∀i,(Subtype.val '' C)ᶜ∈Ns i)

def rawTriv(k:ℕ)(ℓ:Λ):Prop:=∃hk:ℓ∈D.free k,PTriv (D.gap k ℓ hk)

include hX hΩ in
theorem raw_triv_meas(k:ℕ):MeasurableSet {ℓ|rawTriv Hs Ls Ω φ D k ℓ}:=
  D.trivBorel k

include hX hCompact in
theorem actual_raw_triv_iff(k:ℕ)(ℓ:Λ)(hk:ℓ∈D.free k):
    rawTriv Hs Ls Ω φ D k ℓ↔PTriv (D.gap k ℓ hk):=
  ⟨fun h=>by obtain ⟨_,ht⟩:=h;exact ht,fun ht=>⟨hk,ht⟩⟩

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (L:LowSystem H)(Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Ar:Type}(b:Ar→Arc P h)
variable (q:X→physicalDomain U K)(hq:IsProperMap q)

def rawSelected (H:Sys (physicalDomain U K) (physicalF U K) P h) (_L:LowSystem H)
    (b:Ar→Arc P h) (q:X→physicalDomain U K) (_hq:IsProperMap q) (k:ℕ)(ℓ:Λ)(α:Ar):Prop:=∃hk:ℓ∈D.free k,
  ∃B:MarkedPath (Y:=physicalDomain U K) (b α),B.path=q∘D.gap k ℓ hk

include hΩ C Ex in
theorem raw_selected_meas(k:ℕ)(α:Ar):MeasurableSet {ℓ|rawSelected Hs Ls Ω φ D H L b q hq k ℓ α}:=
  D.markedBorel C H L Ex q hq k (b α)

include C Ex in
theorem actual_raw_selected_iff(k:ℕ)(ℓ:Λ)(hk:ℓ∈D.free k)(α:Ar):
    rawSelected Hs Ls Ω φ D H L b q hq k ℓ α↔
      ∃B:MarkedPath (Y:=physicalDomain U K) (b α),B.path=q∘D.gap k ℓ hk:=
  ⟨fun h=>by obtain ⟨_,ht⟩:=h;exact ht,fun ht=>⟨hk,ht⟩⟩

end GeneralMultibrot.ActualALSewnLiteralBorel
