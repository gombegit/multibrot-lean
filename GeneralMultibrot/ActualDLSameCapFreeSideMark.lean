/-
Normalize the global degree-one common-cap end map by the genuine
constant deck from one whole marked free side. This aligns every
subslot through the same chosen physical charts, not a separate
deck chosen for each inverse interval.
-/
module
public import GeneralMultibrot.ActualDLGlobalReturnCalibration

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

def endTransportShift {U K V T:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates V T)
    {ι:ℂ→ℂ}(E:EndTransport A.P B.P ι A.h B.h)(n:ℤ):
    EndTransport A.P B.P ι A.h B.h where
  T:=fun z=>E.T z+n
  k:=fun x=>E.k x+n
  d:=E.d.add_const _
  m:=fun z hz=>CanonicalIdeal.add_mem (E.m hz) n
  c:=fun z hz=>by rw [B.chart.af.per (E.m hz) n,E.c _ hz]
  per:=fun z hz=>by
    rw [E.per _ hz]
    ring
  kc:=E.kc.add continuous_const
  km:=fun x y h=>by
    change E.k x+(n:ℝ)<E.k y+(n:ℝ)
    linarith [E.km h]
  ks:=fun y=>by
    obtain ⟨x,hx⟩:=E.ks (y-n)
    refine ⟨x,?_⟩
    change E.k x+(n:ℝ)=y
    rw [hx]
    ring
  kp:=fun x=>by rw [E.kp];ring
  low:=fun x=>by simpa using (E.low x).add_const (n:ℂ)

/-- Exact simultaneous deck normalization of the whole old-tree
side under the same physical common-cap map. The source/target
petal free-side transitions, obtained before enlarging to whole
trees, determine ONE integer offset on the coherent interval. -/
theorem actual_same_cap_free_side_alignment
    {U K T V Q E:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RC:ReflectedOrdinaryEnd C.theta C.P C.h)
    {ι:ℂ→ℂ}(Epetal:EndTransport A.P C.P ι A.h C.h)(Etree:EndTransport B.P D.P ι B.h D.h)
    {Js Jt:ℂ→ℂ}(Jsi:InjOn Js (S B.h))(Jti:InjOn Jt (S D.h))
    (Jse:∀z∈S B.h,A.P (Js z)=B.P z)(Jte:∀z∈S D.h,C.P (Jt z)=D.P z)
    (JsIm:Js '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (JtIm:Jt '' S D.h=S C.h∩(C.P ⁻¹'E)ᶜ)
    {I₀ I₁:Set ℝ}(hI:IsPreconnected I₀)(hIn:I₀.Nonempty)
    {bs bt:ℝ→ℝ}(bsc:ContinuousOn bs I₀)(btc:ContinuousOn bt I₁)
    (hm:MapsTo Epetal.k I₀ I₁)
    (bsL:∀x∈I₀,Tendsto (invFunOn Js (S B.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (bs x:ℂ)))
    (btL:∀x∈I₁,Tendsto (invFunOn Jt (S D.h)) (𝓝[S C.h] (x:ℂ)) (𝓝 (bt x:ℂ)))
    (hFreeS:∀x∈I₀,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hFreeT:∀x∈I₁,RC.axisPhase x∉closure (C.theta '' (E\Q))):
    ∃n:ℤ,∀x∈I₀,(endTransportShift B D Etree n).k (bs x)=bt (Epetal.k x):=by
  have hμL:∀x∈I₀,Tendsto Epetal.T (𝓝[S A.h] (x:ℂ)) (𝓝[S C.h] (Epetal.k x:ℂ)):=
    fun x _=>tendsto_nhdsWithin_iff.mpr ⟨Epetal.low x,eventually_mem_nhdsWithin.mono Epetal.m⟩
  have hLocal:∀x∈I₀,∀ᶠ z in 𝓝[S A.h] (x:ℂ),C.P (Epetal.T z)=ι (A.P z):=
    fun x _=>eventually_mem_nhdsWithin.mono fun z hz=>Epetal.c _ hz
  obtain ⟨j,hj⟩:=actual_global_return_slot_calibration A B C D RA RC Jsi Jti Jse Jte
    JsIm JtIm Etree.m Etree.c hI hIn bsc btc Epetal.kc.continuousOn Etree.kc hm
    bsL btL Etree.low hμL hLocal hFreeS hFreeT
  refine ⟨-j,fun x hx=>?_⟩
  change Etree.k (bs x)+((-j:ℤ):ℝ)=bt (Epetal.k x)
  rw [hj x hx]
  push_cast
  ring

end GeneralMultibrot.ActualDLRealAttachment
