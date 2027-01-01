/- Exact real marked lists, original↔model whole strip reciprocal
dictionary for the same physical coordinates. Both source and
model use the very same finite side index; the model does not
supply an analytic width comparison. Recovery draft unchecked. -/
module
public import GeneralMultibrot.ActualALLagMarkedTransport
public import GeneralMultibrot.ActualALAlignedTopologicalInverse
public import GeneralMultibrot.ActualALCalibratedRegistry

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALActualHybridEndMap
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualALCalibratedRegistry GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualFilledAccessMarkTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}(A:PhysicalLagContext G V A₀ N)
  {k p:ℕ}(L:LagEmbeddedDisk A k)(K Mk Mk':Fin p→Set ℂ)
  (B:MarkedSystem (A.time.A k).D (fun l=>(A.time.A k).H '' K l))
  (D:LagMarkedTransport A L K Mk Mk' B)

/-- Literal original inverse topological end, aligned to the
already selected forward hybrid end lift, including every real
mark and deck offset. -/
theorem actual_AL_lag_reverse_model_ends (hC:∀l,IsCompact (K l))
    (hKo:PhysicalHoles (lagPhysicalDisk A k) K)
    (hK'o:PhysicalHoles (lagModelDisk A k) (fun l=>A.support.J '' K l)):
    ∃R:∀l,TopologicalEndTransport (D.model.P (some l)) (D.phys.P (some l)) A.support.J.symm
      (D.model.h (some l)) (D.phys.h (some l)),
      (∀l z,z∈S (D.phys.h (some l))→(R l).T ((D.Q l).T z)=z)∧
      (∀l z,z∈S (D.model.h (some l))→(D.Q l).T ((R l).T z)=z)∧
      (∀l x,(R l).b ((D.Q l).b x)=x)∧
      ∀l x,(D.Q l).b ((R l).b x)=x:=by
  let J:=A.support.J
  let X:=physicalDomain (lagPhysicalDisk A k) K
  let Y:=physicalDomain (lagModelDisk A k) (fun l=>J '' K l)
  obtain ⟨b',hJ'⟩:=A.support.qc.inverse_isQCAnalytic
  have he:A.support.qc.1.1.homeomorph (⇑J)=J:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  rw [he] at hJ'
  have hslope:Tendsto (fun z:ℂ=>J.symm z/z) (cobounded ℂ) (𝓝 A.support.slope⁻¹):=
    inverse_exterior_normalization A.support.slopeNe A.support.slopeLim (tendsto_homeomorph_cobounded J.symm)
      (Eventually.of_forall J.apply_symm_apply)
  have hYX:MapsTo J.symm Y X:=by
    intro z hz
    refine ⟨by change J (J.symm z)∈lagModelDisk A k;rw [J.apply_symm_apply];exact hz.1,?_⟩
    intro he
    obtain ⟨l,hl⟩:=mem_iUnion.mp he
    exact hz.2 (mem_iUnion.mpr ⟨l,⟨J.symm z,hl,J.apply_symm_apply _⟩⟩)
  have hOut(l:Fin p):X⊆(K l)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.mpr ⟨l,he⟩)
  have hOut'(l:Fin p):Y⊆(J '' K l)ᶜ:=fun z hz he=>hz.2 (mem_iUnion.mpr ⟨l,he⟩)
  have hI(l:Fin p):J.symm '' (J '' K l)=K l:=by rw [image_image];simp
  have hOne(l:Fin p):
      ∃R:TopologicalEndTransport (D.model.P (some l)) (D.phys.P (some l)) J.symm
        (D.model.h (some l)) (D.phys.h (some l)),
      (∀z∈S (D.phys.h (some l)),R.T ((D.Q l).T z)=z)∧
      (∀z∈S (D.model.h (some l)),(D.Q l).T (R.T z)=z)∧
      (∀x:ℝ,R.b ((D.Q l).b x)=x)∧∀x:ℝ,(D.Q l).b (R.b x)=x:=by
    obtain ⟨_,U,_⟩:=actual_hybrid_marked_end_map (D.model.ext l) (D.phys.ext l)
      ((hC l).image J.continuous) (hC l) hJ' (hI l) (inv_ne_zero A.support.slopeNe) hslope
      (D.model.Uend l) (D.phys.Uend l) (D.model.refl l) (D.phys.refl l)
      hKo.openDomain (hOut' l) (hOut l) hYX
    exact actual_AL_aligned_topological_inverse (D.phys.S.af (some l)) (D.model.S.af (some l)) (D.Q l) U
  choose R hR hT hbR hbT using hOne
  exact ⟨R,hR,hT,hbR,hbT⟩

/-- Transport the chosen large-surface mark representatives, not
a separately enumerated circular list. All padded intervals
carry the exact same finite side labels and arbitrary deck turns. -/
theorem actual_AL_lag_calibrated_mark_lists (num:Fin p→ℕ)(r:Fin p→ℕ→ℝ)
    (hlt:∀l v,v<num l → r l v<r l (v+1))(hPer:∀l,r l (num l)=r l 0+1)
    (hMarks:∀l x,x∈actualSewnRealRayMarks hd c (Mk l) (A.time.A k).H (B.refl l)↔
      ∃v:Fin (num l),∃n:ℤ,x=r l v+n):
    ∃r₀ r₁:Fin p→ℕ→ℝ,
      (∀l v,(D.P l).k (r₀ l v)=r l v)∧(∀l v,(D.Q l).b (r₀ l v)=r₁ l v)∧
      (∀l v,v<num l → r₀ l v<r₀ l (v+1))∧(∀l,r₀ l (num l)=r₀ l 0+1)∧
      (∀l v,v<num l → r₁ l v<r₁ l (v+1))∧(∀l,r₁ l (num l)=r₁ l 0+1)∧
      (∀l x,x∈actualRealRayMarks hd c (Mk l) (D.phys.refl l)↔∃v:Fin (num l),∃n:ℤ,x=r₀ l v+n)∧
      (∀l x,x∈actualRealRayMarks hd A.support.a (Mk' l) (D.model.refl l)↔∃v:Fin (num l),∃n:ℤ,x=r₁ l v+n)∧
      ∀m:ℕ,∀l,
        (∀v:Fin m,(D.P l).k (paddedLo num r₀ l v)=paddedLo num r l v)∧
        (∀v:Fin m,(D.P l).k (paddedHi num r₀ l v)=paddedHi num r l v)∧
        (∀v:Fin m,(D.Q l).b (paddedLo num r₀ l v)=paddedLo num r₁ l v)∧
        (∀v:Fin m,(D.Q l).b (paddedHi num r₀ l v)=paddedHi num r₁ l v):=by
  let r₀:Fin p→ℕ→ℝ:=fun l v=>Classical.choose ((D.P l).ks (r l v))
  have hP(l:Fin p)(v:ℕ):(D.P l).k (r₀ l v)=r l v:=Classical.choose_spec ((D.P l).ks (r l v))
  have hLt₀(l:Fin p)(v:ℕ)(hv:v<num l):r₀ l v<r₀ l (v+1):=(D.P l).km.lt_iff_lt.mp (by rw[hP,hP];exact hlt l v hv)
  have hPer₀(l:Fin p):r₀ l (num l)=r₀ l 0+1:=(D.P l).km.injective (by rw[hP,(D.P l).kp,hP,hPer])
  have hM₀(l:Fin p)(x:ℝ):x∈actualRealRayMarks hd c (Mk l) (D.phys.refl l)↔
      ∃v:Fin (num l),∃n:ℤ,x=r₀ l v+n:=by
    rw [D.Pmarks,hMarks]
    constructor
    · rintro ⟨v,n,he⟩
      exact ⟨v,n,(D.P l).km.injective (by rw[he,real_boundary_int_shift,hP])⟩
    · rintro ⟨v,n,rfl⟩
      exact ⟨v,n,by rw[real_boundary_int_shift,hP]⟩
  let r₁:Fin p→ℕ→ℝ:=fun l v=>(D.Q l).b (r₀ l v)
  obtain ⟨hLt₁,hPer₁,hM₁,hPads⟩:=actual_transported_complete_mark_list D.Q num r₀
    (fun l=>actualRealRayMarks hd c (Mk l) (D.phys.refl l))
    (fun l=>actualRealRayMarks hd A.support.a (Mk' l) (D.model.refl l))
    D.Qmarks hLt₀ hPer₀ hM₀
  refine ⟨r₀,r₁,hP,fun _ _=>rfl,hLt₀,hPer₀,hLt₁,hPer₁,hM₀,hM₁,?_⟩
  intro m l
  exact ⟨fun v=>by by_cases hv:v.val<num l <;> simp [paddedLo,hv,hP],
    fun v=>by by_cases hv:v.val<num l <;> simp [paddedHi,hv,hP],
    (hPads m l).1,(hPads m l).2⟩

end GeneralMultibrot.ActualALMeasuredSelection
