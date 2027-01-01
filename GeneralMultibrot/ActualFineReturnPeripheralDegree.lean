/-
Private general-degree Multibrot AL S4. Derive the true finer island
peripheral covering degree INSIDE an already constructed coarse filled
return: the local analytic return need not be an entire function of its
filled coordinate. Delete actual finite physical postcritical values for
the larger regular cover, use the actual full fine-complement cover
for the marked peripheral lift, and identify the regular marked fine
fiber through the two genuinely injective physical caps. This is the
correct local count, not the total coarse return degree.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.ActualFilledFineObstacles
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.ActualFinePeripheralMarkDegree

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFilledFineCover
open GeneralMultibrot.ActualFilledFineObstacles GeneralMultibrot.ActualFinePeripheralMarkDegree
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualFineReturnPeripheralDegree
set_option maxHeartbeats 2200000

/-- Local continuous map of a compact hole transports its entire
actual low-end filter. G needs to be analytic only in its true filled
neighborhood, not on the whole plane. -/
theorem actual_local_physical_cover_end_approach {D X K K':Set ℂ}{G P:ℂ→ℂ}{h:ℝ}
    (hD:IsOpen D)(hX:X⊆D)(hK:K⊆D)(hG:ContinuousOn G D)(hGK:MapsTo G K K')
    (A:AF X (𝓝ˢ K) P h):∀O∈𝓝ˢ K',∃δ>0,∀z∈S h,z.im<δ→G (P z)∈O:=by
  intro O hO
  let V:=D∩G ⁻¹' interior O
  have hV:IsOpen V:=hG.isOpen_inter_preimage hD isOpen_interior
  have hKV:K⊆V:=fun z hz=>⟨hK hz,mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO _ (hGK hz))⟩
  obtain ⟨δ,hδ,hLow⟩:=A.low V (hV.mem_nhdsSet.mpr hKV)
  exact ⟨δ,hδ,fun z hz hzi=>interior_subset (hLow z hz hzi).2⟩

/-- Genuine small-compact marked return degree within any true coarse
filled return. Source and target fine compact sets are actual cap
images of physical Kf,Kf′. The peripheral degree e is derived by
true uniform strip lifting and equals the regular physical mark fiber
inside Kf. -/
theorem actual_fine_return_local_deck_degree {d t:ℕ}(hd:2≤d)(c:ℂ)
    {Y₀ Y₀' K₀ K₀':Set ℂ}(A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀')
    (hCV:Disjoint Y₀' (criticalValueSet d c t))
    {G:ℂ→ℂ}(GM:MapsTo G A.D B.D)(hG:DifferentiableOn ℂ G A.D)(hProp:IsProperMap GM.restrict)
    (hGcap:MapsTo G A.C B.C)(hGann:MapsTo G (A.D\A.C) (B.D\B.C))
    (hRel:∀z∈A.D,B.Q (G z)=((criticalIter d c)^[t]) (A.Q z))
    {Kf Kf' Z:Set ℂ}(hKf:Kf⊆K₀)(hKf':Kf'⊆K₀')(hKfc:IsCompact Kf)
    (hFf:MapsTo ((criticalIter d c)^[t]) Kf Kf')
    (hZ:IsClosed Z)(hZY:∀w∈B.D\Z,B.Q w∉criticalValueSet d c t)
    {P Q θ θ':ℂ→ℂ}{h k:ℝ}
    (S₁:UniversalEnd (A.D∩G ⁻¹'(B.D\Z)) (𝓝ˢ (A.H '' Kf)) θ P h)
    (S₂:UniversalEnd (B.D\Z) (𝓝ˢ (B.H '' Kf')) θ' Q k)
    {a:ℂ}(ha:a∈Kf')(haNC:a∉criticalValueSet d c t)(haApproach:B.H a∈closure (B.D\Z)):
    ∃ e:ℤ,0<e∧e.toNat={z:ℂ|z∈Kf∧((criticalIter d c)^[t]) z=a}.ncard∧
      ∃T R:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧(∀z∈S h,Q (T z)=G (P z))∧
      (∀z∈S k,G (P (R z))=Q z)∧(∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧(∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)∧
      ∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η:=by
  classical
  let F:=((criticalIter d c)^[t]);let CV:=criticalValueSet d c t
  let Y:=B.D\Z;let X:=A.D∩G ⁻¹'Y
  let K:=A.H '' Kf;let K':=B.H '' Kf'
  have hKAC:K⊆A.C:=(image_mono hKf).trans A.HC.le
  have hKBC:K'⊆B.C:=(image_mono hKf').trans B.HC.le
  have hGlocal:∀z∈Kf,G (A.H z)=B.H (F z):=by
    intro z hz
    have hzC:A.H z∈A.C:=hKAC (mem_image_of_mem _ hz)
    have hfC:B.H (F z)∈B.C:=hKBC (mem_image_of_mem _ (hFf hz))
    apply B.Qcap.injOn (hGcap hzC) hfC
    rw [hRel _ (A.CD hzC)]
    change F (A.Q (A.H z))=B.Q (B.H (F z))
    have hQz:A.Q (A.H z)=z:=A.QH (A.KV (hKf hz))
    have hQf:B.Q (B.H (F z))=F z:=B.QH (B.KV (hKf' (hFf hz)))
    rw [hQz,hQf]
  have hGK:MapsTo G K K':=by
    rintro z ⟨v,hv,rfl⟩
    exact ⟨F v,hFf hv,(hGlocal v hv).symm⟩
  obtain ⟨hXo,hYo,hXp,hCov,hFib⟩:=actual_filled_fine_cover hd c A.Dopen B.Dopen hZ A.Qdiff B.Qdiff hG GM hProp
    A.Qregular hRel hZY
  let M:MapsTo G X Y:=fun _ hz=>hz.2
  have hGn:∀z∈X,deriv G z≠0:=fun z hz=>noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen
    A.Qdiff B.Qdiff hG GM A.Qregular hRel hz.1 (hZY _ hz.2)
  have hEnd:=actual_local_physical_cover_end_approach A.Dopen (show X⊆A.D from inter_subset_left)
    (hKAC.trans A.CD) hG.continuousOn hGK S₁.af
  obtain ⟨T,R,e,he,Td,Rd,Tm,Rm,Te,Re,RT,TR,Tp,Tlow⟩:=actual_cover_low_peripheral_equiv S₁.af S₂ hXo
    (hG.mono inter_subset_left) hGn M hCov hEnd
  obtain ⟨G₀,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,hlim⟩:=actual_reflected_peripheral_boundary S₁.af.h_pos he Td Tm
    (fun z hz w hw heq=>by have h:=congrArg R heq;simpa [RT _ hz,RT _ hw] using h) Tp Tlow
  have hbs:=actual_periodic_real_cover_surjective he bc bp
  have Rlo:∀x:ℝ,∃y:ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (y:ℂ)):=by
    intro x;obtain ⟨y,hy⟩:=hbs x
    exact ⟨y,by simpa [hy] using actual_reflected_cover_inverse_mark (k:=k) S₁.af.h_pos RT Gd Gi GE Gneg Gax y⟩
  have Rper:=actual_peripheral_reverse_deck Tm Rm RT TR Tp
  have Rlow:=actual_reflected_inverse_low (h:=h) he Rper Rlo
  let Zc:=B.H '' (K₀'∩CV)
  have hQH:∀z∈K₀',B.Q (B.H z)=z:=fun z hz=>B.QH (B.KV hz)
  have hZc:B.D∩B.Q ⁻¹'CV=Zc:=exact_fine_obstacle_in_filled_chart B.CD B.HC hQH B.exterior hCV
  have hCVfin:CV.Finite:=(Set.finite_Icc 1 t).image _
  have hZcfin:Zc.Finite:=(hCVfin.subset inter_subset_right).image _
  let W:=B.D\Zc;let D:=A.D∩G ⁻¹'W
  have hAvoid:∀z∈W,B.Q z∉CV:=fun z hz hv=>hz.2 (hZc ▸ (show z∈B.D∩B.Q ⁻¹'CV from ⟨hz.1,hv⟩))
  obtain ⟨hDo,hWo,hDp,hCovD,hFibs⟩:=actual_filled_fine_cover hd c A.Dopen B.Dopen hZcfin.isClosed A.Qdiff B.Qdiff hG GM hProp
    A.Qregular hRel hAvoid
  let MD:MapsTo G D W:=fun _ hz=>hz.2
  have hReg:∀z∈D,deriv G z≠0:=fun z hz=>noncritical_filled_return_of_physical_avoidance hd c A.Dopen B.Dopen
    A.Qdiff B.Qdiff hG GM A.Qregular hRel hz.1 (hAvoid _ hz.2)
  have hYW:Y⊆W:=by
    intro z hz;refine ⟨hz.1,?_⟩
    intro heq
    have hzC:B.Q z∈CV:=(show z∈B.D∩B.Q ⁻¹'CV from hZc.symm ▸ heq).2
    exact hZY z hz hzC
  have hXexact:X=D∩G ⁻¹'Y:=by
    ext z;constructor
    · rintro ⟨hz,hzy⟩;exact ⟨⟨hz,hYW hzy⟩,hzy⟩
    · exact fun hz=>⟨hz.1.1,hz.2⟩
  let w:=B.H a
  have hwK:w∈K':=mem_image_of_mem _ ha
  have hwW:w∈W:=by
    refine ⟨B.CD (hKBC hwK),?_⟩
    intro heq
    have hwCV:B.Q w∈CV:=(show w∈B.D∩B.Q ⁻¹'CV from hZc.symm ▸ heq).2
    exact haNC ((hQH a (hKf' ha)) ▸ hwCV)
  have hRegK:∀z∈K,G z=w→z∈D:=fun z hz heq=>⟨A.CD (hKAC hz),by change G z∈W;rw [heq];exact hwW⟩
  have hFin:{z:ℂ|z∈D∧G z=w}.Finite:=(hFibs _ hwW).subset (fun z hz=>⟨hz.1.1,hz.2⟩)
  have hLocal:=actual_fine_peripheral_degree_eq_regular_mark he hDo hWo (hG.mono inter_subset_left) hReg MD hCovD hXexact
    S₁ S₂ (hKfc.image A.H.continuous) Tm Rm TR RT Te Re Tp Tlow Rlow ⟨hwK,hwW,haApproach⟩ hRegK hFin rfl
  let Sphys:Set ℂ:={z:ℂ|z∈Kf∧F z=a}
  have hFiber:A.H '' Sphys={z:ℂ|z∈K∧G z=w}:=by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨mem_image_of_mem _ hv.1,(hGlocal _ hv.1).trans (congrArg B.H hv.2)⟩
    · rintro ⟨⟨v,hv,rfl⟩,heq⟩
      exact ⟨v,⟨hv,B.H.injective ((hGlocal _ hv).symm.trans heq)⟩,rfl⟩
  have hDeg:e.toNat=Sphys.ncard:=hLocal.symm.trans (hFiber ▸ Set.ncard_image_of_injective Sphys A.H.injective)
  exact ⟨e,he,hDeg,T,R,Td,Rd,Tm,Rm,Te,Re,RT,TR,Tp,Tlow,Rlow⟩

end GeneralMultibrot.ActualFineReturnPeripheralDegree
