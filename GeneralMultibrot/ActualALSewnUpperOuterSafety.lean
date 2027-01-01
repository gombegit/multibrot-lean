/- Recovery reconstruction: actual enlarged physical collar
closures remain compact inside the same selected outer trim. The
complete true outer low collar cannot land in an upper inner mark. -/
module
public import GeneralMultibrot.ActualALSewnUpperFullTails
public import GeneralMultibrot.ActualPrimitiveUpperSegmentChain
public import GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperFrameAtlas
open GeneralMultibrot.ActualALSewnThinFrameSurface GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitiveThinEndProjection
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnUpperOuterSafety
set_option maxHeartbeats 3000000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {K₀:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles B.D K₀)
variable (H:Sys (physicalDomain B.D K₀) (physicalF B.D K₀) P h)
variable (L:LowSystem H)(Ex:EndExhaustion (U:=B.D) (K:=K₀) P h)
variable {V:Set ℂ}{r₀ b₀:ℝ}
def W (_H:Sys (physicalDomain B.D K₀) (physicalF B.D K₀) P h) (i:ZMod p):Set ℂ:=fill (K:=K₀) (P:=P) (phase i) (Q.big i)

include C Ex in
theorem actual_large_compact_inside_outer
    (hV:IsOpen V)(hVsub:closure V⊆B.D)
    (hB:0<r₀∧r₀<b₀∧b₀<h none)
    (hOutside:B.D\closure V=P none '' S r₀)
    (hBoundary:frontier V=(fun x:ℝ=>P none ((x:ℂ)+(r₀:ℂ)*Complex.I)) '' Icc 0 1)
    (hQbig:∀i,Q.big i<h (some (phase i)))
    (hLarge:∀i,Q.large i=Subtype.val⁻¹'W Q H i)
    (hDis:∀i,Disjoint (((↑):target R→ℂ) '' Q.large i) (P none '' S b₀))
    (hPunc:punctures R⊆⋃i,K₀ i)(i:ZMod p):
    IsOpen (W Q H i)∧IsCompact (closure (W Q H i))∧closure (W Q H i)⊆V:=by
  have hb:0<Q.big i:=(Q.pos i).trans (Q.lt i)
  have hOpen:IsOpen (W Q H i):=actual_fill_open C H Ex _ hb (hQbig i).le
  obtain ⟨T,hTc,hTB,hWT⟩:=actual_low_filled_compact_buffer C H (phase i) hb (hQbig i)
  have hCl:closure (W Q H i)⊆T:=closure_minimal hWT hTc.isClosed
  have hWcl:IsCompact (closure (W Q H i)):=hTc.of_isClosed_subset isClosed_closure hCl
  let O:=P none '' S b₀
  have hO:IsOpen O:=image_open (H.af none) (isOpen_S _) (S_mono hB.2.2.le)
  have hWdis:Disjoint (W Q H i) O:=by
    refine disjoint_left.2 ?_
    rintro z hz ⟨u,hu,rfl⟩
    have hY: P none u∈physicalDomain B.D K₀:=(H.af none).maps (S_mono hB.2.2.le hu)
    have hReg:P none u∈target R:=⟨hY.1,fun h=>hY.2 (hPunc h)⟩
    let x:target R:=⟨P none u,hReg⟩
    have hX:x∈Q.large i:=by rw[hLarge];exact hz
    exact disjoint_left.1 (hDis i) ⟨x,hX,rfl⟩ ⟨u,hu,rfl⟩
  have hWavoid:closure (W Q H i)⊆Oᶜ:=(closure_minimal (disjoint_left.1 hWdis) hO.isClosed_compl)
  refine ⟨hOpen,hWcl,?_⟩
  intro z hz
  by_contra hNot
  have hzB:z∈B.D:=hTB (hCl hz)
  have hzO:z∈O:=by
    by_cases hC:z∈closure V
    · have hFront:z∈frontier V:=by rw[frontier, hV.interior_eq]; exact ⟨hC,hNot⟩
      rw[hBoundary] at hFront
      obtain ⟨x,hx,rfl⟩:=hFront
      exact ⟨(x:ℂ)+(r₀:ℂ)*Complex.I,by simp[S,hB.1,hB.2.1],rfl⟩
    · have hh:z∈B.D\closure V:=⟨hzB,hC⟩
      rw[hOutside] at hh
      exact image_mono (S_mono hB.2.1.le) hh
  exact hWavoid hz hzO

variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}{w₀:target R}(u:Fin (n+1)≃Sheet w₀)
variable (Ltiny:LowSystem H)(a:Option (Fin p)→ℝ)
variable (E:trimmed H L (fun _=>0)≃ₜtrimmed H L a)
variable (hZ:trimmed H L (fun _=>0)=physicalDomain B.D K₀)
variable (hY:trimmed H L a⊆target R)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u

theorem actual_qFrame_outer_avoids_large
    (ha:∀i,0≤a i∧a i<L.k i/2)
    (hSmall:Ltiny.k none≤L.k none/2)
    (hTiny:Ltiny.k none+a none≤b₀)
    (hDis:∀i,Disjoint (((↑):target R→ℂ) '' Q.large i) (P none '' S b₀))
    (hEf:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun i=>radialPush (a i) (L.k i/2)) x)
    (x:upper u (trimmed H L a))
    (hx:qFrame u H L a E hZ hY x∈O H Ltiny none):
    ∀i:ZMod p,π x.val∉Q.large i:=by
  obtain ⟨z,hz,hEq⟩:=hx
  let z':=radialLift (radialPush (a none) (L.k none/2)) z
  have hzL:z∈S (L.k none):=S_mono (hSmall.trans (half_le_self (L.pos none).le)) hz
  have hR:0<L.k none/2:=half_pos (L.pos none)
  have hzR:z.im<L.k none/2:=hz.2.trans_le hSmall
  have hzI:z'.im=radialPush (a none) (L.k none/2) z.im:=radialLift_im _ _
  have hFrac:(L.k none/2-z.im)/(L.k none/2)≤1:=(div_le_iff₀ hR).2 (by linarith[hz.1])
  have hMax:0≤max 0 ((L.k none/2-z.im)/(L.k none/2)):=le_max_left _ _
  have hMax':max 0 ((L.k none/2-z.im)/(L.k none/2))≤1:=max_le zero_le_one hFrac
  have hz'S:z'∈S b₀:=by
    rw[S,mem_setOf_eq,hzI,radialPush]
    refine ⟨add_pos_of_pos_of_nonneg hz.1 (mul_nonneg (ha none).1 hMax),?_⟩
    have hm:=mul_le_mul_of_nonneg_left hMax' (ha none).1
    linarith[hz.2,hTiny]
  let x₀:trimmed H L (fun _=>0):=(Homeomorph.setCongr hZ).symm (qFrame u H L a E hZ hY x)
  have hF:(E x₀:ℂ)=P none z':=by
    rw[hEf]
    exact radialMap_eq H L (fun _=>le_rfl) (fun i=>(ha i).1) (actual_radial_push_maps H L a ha) hzL hEq
  have hPhys:(π x.val).val∈P none '' S b₀:=⟨z',hz'S,hF.symm.trans (actual_qFrame_physical_push u H L a E hZ hY x)⟩
  intro i hi
  exact disjoint_left.1 (hDis i) ⟨π x.val,hi,rfl⟩ hPhys

end GeneralMultibrot.ActualALSewnUpperOuterSafety
