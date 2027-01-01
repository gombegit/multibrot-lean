/-
Private general-degree Multibrot AL4.3. One genuinely chosen
finite marked line partition for the complete actual family of
physical fine islands in a sewn filled domain, simultaneously
valid for EVERY complete cusp-avoiding path. The chosen lists
are EXACT ordinary access labels of actual physical external
rays, and the only numeric count is the genuine per-island
physical ray-pair count. The actual FULL cover system retains
its outer end; the argument also works for two inner islands.
-/
module
public import GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
public import GeneralMultibrot.CanonicalActualSewnFullSystemGaps

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval Bornology
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalActualSewnFiniteGaps
open GeneralMultibrot.CanonicalActualConstructSewnPairedIsland
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.CanonicalActualSewnFullSystemGaps
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.CanonicalActualSewnRayFamilyGaps
set_option maxHeartbeats 2800000

/-- Actual finite marked partitions of a complete sewn physical
fine-island family. The partitions are chosen BEFORE the path,
and their exact physical access and finite-gap properties are
uniform over all complete cusp-free paths in the sewn disk. -/
theorem actual_sewn_ray_family_finite_gaps {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y₀ K₀:Set ℂ}(A:FilledEnd Y₀ K₀)(hYb:IsBounded Y₀)(hYavoid:Y₀⊆K₀ᶜ)(hK₀:IsCompact K₀)
    {m:ℕ}{ι:Type*}(K M:Fin m→Set ℂ)(e:Fin m→ι)
    (hKsub:∀i,K i⊆K₀)(hK:∀i,IsCompact (K i))(hKc:∀i,IsPreconnected (K i))
    (hKf:∀i,IsPreconnected (K i)ᶜ)(hKn:∀i,(K i).Nontrivial)
    (hKF:∀i,K i⊆filledJuliaSet d c)(hMK:∀i,M i⊆K i)
    (hMeet:∀{i j:Fin m},i≠j→K i∩K j⊆⋃j,M j)
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{N:ι→Filter ℂ}{φ θ:Fin m→ℂ→ℂ}
    (H:Sys (A.D\A.H '' (⋃j,K j)) N P h)
    (E:∀i,ExteriorPair (A.H '' K i) (φ i) (θ i))
    (U:∀i,UniversalEnd (A.D\A.H '' (⋃j,K j)) (𝓝ˢ (A.H '' K i)) (θ i) (P (e i)) (h (e i)))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P (e i)) (h (e i)))
    (hRay:∀i,(actualRayLandingPairs hd c (M i)).Finite)
    (hRayN:∀i,(actualRayLandingPairs hd c (M i)).Nonempty)
    (hComp:∀i,∀ v∈actualRayLandingPairs hd c (M i),∃ a b:ℝ,
      a<b∧b<a+1∧(v.1=stripExp (0,a)∨v.1=stripExp (0,b))∧
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 v.2)∧
      (K i∩connectedComponentIn (actualClosedRay hd c a v.2∪actualClosedRay hd c b v.2)ᶜ
        (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K i∩connectedComponentIn (actualClosedRay hd c a v.2∪actualClosedRay hd c b v.2)ᶜ
        (physicalStrip hd c (1,(b+a+1)/2))).Nonempty):
    ∃b:Fin m→ℕ,∃r:Fin m→ℕ→ℝ,
      (∀i,0<b i∧b i≤(actualRayLandingPairs hd c (M i)).ncard∧
        (∀j<b i,r i j<r i (j+1))∧r i (b i)=r i 0+1∧
        ∀x:ℝ,x∈actualSewnRealRayMarks hd c (M i) A.H (R i)↔∃j:Fin (b i),∃n:ℤ,x=r i j+n)∧
      ∀γ:C(I,ℂ),(∀t,γ t∈A.D)→(∀t,γ t∉A.H '' (⋃i,M i))→
      {st:I×I|st∈actualContactGaps (γ⁻¹' (⋃i,A.H '' K i))∧
        ¬∃ i:Fin m,∃ β:ProperIdealPath (h (e i)) 0 0 univ univ,
          γ st.1∈A.H '' K i∧γ st.2∈A.H '' K i∧
          (∀t∈Ioo (0:I) 1,P (e i) (β.path t)=γ (Icc.convexComb st.1 st.2 t))∧
          ∃j:Fin (b i),∃n:ℤ,(β.path 0).re∈Ioo (r i j+n) (r i (j+1)+n)∧
            (β.path 1).re∈Ioo (r i j+n) (r i (j+1)+n)}.Finite:=by
  classical
  let X:=A.D\A.H '' (⋃j,K j)
  have hZ:⋃j,K j⊆filledJuliaSet d c:=iUnion_subset hKF
  have hX(i:Fin m):X⊆A.D\A.H '' K i:=fun z hz=>⟨hz.1,fun he=>hz.2 ((image_mono (subset_iUnion K i)) he)⟩
  have hXo:IsOpen X:=A.Dopen.sdiff ((isCompact_iUnion hK).image A.H.continuous).isClosed
  choose b r B hb hbCount hlt hper hBK hBH hBJ hOrd hBM using fun i=>
    actual_construct_sewn_paired_island hd hc A hYb hYavoid hK₀ (hKsub i) (hK i) (hKc i) (hKf i) (hKn i)
      (hKF i) (hMK i) (hX i) (U i) (hRay i) (hRayN i) (hComp i)
  have hMarks(i:Fin m):∀x:ℝ,x∈actualSewnRealRayMarks hd c (M i) A.H (R i)↔∃j:Fin (b i),∃n:ℤ,x=r i j+n:=by
    have E':ExteriorPair ((B i).H '' (B i).K) (φ i) (θ i):=by rw [hBK i,hBH i];exact E i
    have U':UniversalEnd X (𝓝ˢ ((B i).H '' (B i).K)) (θ i) (P (e i)) (h (e i)):=by rw [hBK i,hBH i];exact U i
    have hK':IsCompact (B i).K:=by rw [hBK i];exact hK i
    have hKF':(B i).K⊆filledJuliaSet d c:=by rw [hBK i];exact hKF i
    have hMK':M i⊆(B i).K:=by rw [hBK i];exact hMK i
    have hX':X⊆((B i).H '' (B i).K)ᶜ:=by rw [hBK i,hBH i];exact fun z hz=>(hX i hz).2
    have hTr:=actual_sewn_real_marks_transport (Y:=(B i).Y) hd hc (B i).H hK' hKF' hMK'
      E' (B i).E U' hX' (R i) (B i).R (B i).T (by
        intro u p hu hp hLand
        rw [hBH i,hBJ i]
        exact actual_fine_sewn_ray_tail hd hc A ((hMK i).trans (hKsub i)) hZ hu hp hLand)
    have hExact:=actual_sewn_sorted_marks_exact (X:=X) hd (B i) (R i) (hOrd i) hTr
    rwa [hBH i] at hExact
  refine ⟨b,r,fun i=>⟨hb i,hbCount i,hlt i,hper i,hMarks i⟩,?_⟩
  intro γ hγ hNo
  let Ks:=fun i=>A.H '' K i
  have hKs(i:Fin m):IsCompact (Ks i):=(hK i).image A.H.continuous
  have hMeetS:∀{i j:Fin m},i≠j→Ks i∩Ks j⊆A.H '' (⋃j,M j):=by
    intro i j hij _ hz
    obtain ⟨x,hx,rfl⟩:=hz.1
    obtain ⟨y,hy,he⟩:=hz.2
    have hxy:y=x:=A.H.injective he
    exact mem_image_of_mem _ (hMeet hij ⟨hx,hxy ▸ hy⟩)
  have hCusp:∀i,∀j:Fin (B i).pairs.m,(B i).H ((B i).pairs.pair j).p∈A.H '' (⋃j,M j):=
    fun i j=>(image_mono (subset_iUnion M i)) (hBM i j)
  have hγX:∀t:I,γ t∉⋃i,Ks i→γ t∈X:=by
    intro t ht
    refine ⟨hγ t,?_⟩
    intro he
    apply ht
    rwa [←image_iUnion]
  exact actual_finite_sewn_nontrivial_gaps_full_system hd hc Ks e H hXo E hKs hMeetS
    (fun i z hz=>(hX i hz).2) U R b r B hCusp γ hNo hγX

end GeneralMultibrot.CanonicalActualSewnRayFamilyGaps
