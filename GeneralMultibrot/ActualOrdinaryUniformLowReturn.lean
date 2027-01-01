/- Preserve an actual holomorphic return on one uniform low strip
of the already chosen physical petal ring, with its literal degree-d
deck and all ideal limits. The true local collar need not fill the
larger ambient ring. -/
module
public import GeneralMultibrot.ActualCellSystemPetalOrdinaryReturn
public import GeneralMultibrot.ActualDLLocalReturnGlobalGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLInverseCollars
open GeneralMultibrot.ActualDLExactRelativeRingCover
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_global_ordinary_uniform_low_return {X U Y V K T:Set ℂ}
    (hX:IsOpen X)(hKX:K⊆X)
    (A₀:RingCoordinates X K)(A:RingCoordinates U K)
    (B₀:RingCoordinates Y T)(B:RingCoordinates V T)
    (Es:EndTransport A₀.P A.P id A₀.h A.h)
    (Et:EndTransport B₀.P B.P id B₀.h B.h)
    {F f:ℂ→ℂ}(Fd:DifferentiableOn ℂ F (S A₀.h))(Fm:MapsTo F (S A₀.h) (S B₀.h))
    (Fe:∀z∈S A₀.h,B₀.P (F z)=f (A₀.P z))
    {b:ℝ→ℝ}{e:ℕ}(he:0<e)(bc:Continuous b)(bm:StrictMono b)
    (bp:∀x,b (x+1)=b x+(e:ℝ))
    (bL:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (Fp:∀z∈S A₀.h,F (z+1)=F z+(e:ℂ)):
    ∃ε:ℝ,0<ε∧ε≤A.h∧∃μ:ℝ→ℝ,Continuous μ∧StrictMono μ∧Surjective μ∧
      (∀x,μ (x+1)=μ x+(e:ℝ))∧∃L:ℂ→ℂ,
      DifferentiableOn ℂ L (S ε)∧MapsTo L (S ε) (S B.h)∧
      (∀z∈S ε,B.P (L z)=f (A.P z))∧
      (∀z∈S ε,L (z+1)=L z+(e:ℂ))∧
      ∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (μ x:ℂ)):=by
  let h:=invFun Es.k
  have hLeft:LeftInverse h Es.k:=leftInverse_invFun Es.km.injective
  have hRight:RightInverse h Es.k:=rightInverse_invFun Es.ks
  have hHm:StrictMono h:=by
    intro x y hxy
    apply Es.km.lt_iff_lt.mp
    rw[hRight,hRight];exact hxy
  have hHs:Surjective h:=hLeft.surjective
  have hHc:Continuous h:=hHm.monotone.continuous_of_surjective hHs
  have hHp:∀x,h (x+1)=h x+1:=by
    intro x;apply Es.km.injective
    rw[hRight,Es.kp,hRight]
  have hbS:=actual_periodic_real_cover_surjective (e:=(e:ℤ)) (by omega) bc (by simpa using bp)
  let μ:=Et.k∘b∘h
  have hμc:Continuous μ:=Et.kc.comp (bc.comp hHc)
  have hμm:StrictMono μ:=Et.km.comp (bm.comp hHm)
  have hμs:Surjective μ:=Et.ks.comp (hbS.comp hHs)
  have hμp:∀x,μ (x+1)=μ x+(e:ℝ):=by
    intro x;change Et.k (b (h (x+1)))=Et.k (b (h x))+(e:ℝ)
    rw[hHp,bp]
    have H:=actual_real_return_integer_period (D:=1) (ν:=Et.k) (by simpa using Et.kp) (b (h x)) (e:ℤ)
    simpa using H
  have hμEq:∀x,μ (Es.k x)=Et.k (b x):=fun x=>by change Et.k (b (h (Es.k x)))=_;rw[hLeft]
  obtain ⟨Esi,EsImage,EsInv⟩:=actual_same_hole_transport_inverse A₀ A Es
  let H:=invFunOn Es.T (S A₀.h)
  let L:=Et.T∘F∘H
  obtain ⟨δ,hδ,hLow⟩:=A.chart.af.low X (hX.mem_nhdsSet.mpr hKX)
  let ε:=min δ A.h/2
  have hε:0<ε:=half_pos (lt_min hδ A.chart.af.h_pos)
  have hεA:ε≤A.h:=(half_le_self (lt_min hδ A.chart.af.h_pos).le).trans (min_le_right _ _)
  have hεD:ε<δ:=(half_lt_self (lt_min hδ A.chart.af.h_pos)).trans_le (min_le_left _ _)
  have hImage:∀z∈S ε,z∈Es.T '' S A₀.h:=by
    intro z hz
    rw[EsImage]
    have hzA:=S_mono hεA hz
    exact ⟨hzA,hLow _ hzA (hz.2.trans hεD)⟩
  obtain ⟨hInv,Hd⟩:=inv_holo (isOpen_S _) Es.d Esi
  have hHm':MapsTo H (S ε) (S A₀.h):=fun z hz=>invFunOn_mem (hImage z hz)
  have hHd:DifferentiableOn ℂ H (S ε):=Hd.mono hImage
  have hLd:DifferentiableOn ℂ L (S ε):=
    Et.d.comp (Fd.comp hHd hHm') (Fm.comp hHm')
  have hLm:MapsTo L (S ε) (S B.h):=Et.m.comp (Fm.comp hHm')
  have hLe:∀z∈S ε,B.P (L z)=f (A.P z):=by
    intro z hz
    have hHz:=hHm' hz
    have he:Es.T (H z)=z:=invFunOn_eq (hImage z hz)
    change B.P (Et.T (F (H z)))=f (A.P z)
    rw[Et.c _ (Fm hHz),Fe _ hHz]
    have hE:=Es.c _ hHz
    rw[he] at hE
    exact congrArg f hE.symm
  have hHper:∀z∈S ε,H (z+1)=H z+1:=by
    intro z hz
    have hz1:z+1∈S ε:=by simpa using add_mem hz 1
    apply Esi (hHm' hz1) (by simpa using add_mem (hHm' hz) 1)
    rw[Es.per _ (hHm' hz),invFunOn_eq (hImage _ hz1),invFunOn_eq (hImage _ hz)]
  have hLper:∀z∈S ε,L (z+1)=L z+(e:ℂ):=by
    intro z hz
    change Et.T (F (H (z+1)))=Et.T (F (H z))+(e:ℂ)
    rw[hHper _ hz,Fp _ (hHm' hz)]
    simpa only[Int.cast_natCast] using actual_nested_lift_period_int Et.per (F (H z)) (Fm (hHm' hz)) (e:ℤ)
  have hAll:∀x:ℝ,Tendsto H (𝓝[S A.h] (Es.k x:ℂ)) (𝓝[S A₀.h] (x:ℂ)):=by
    intro x
    refine tendsto_nhdsWithin_iff.mpr ⟨EsInv x,?_⟩
    have hE:∀ᶠ z in 𝓝[S A.h] (Es.k x:ℂ),z∈S ε:=by
      filter_upwards[self_mem_nhdsWithin,
        ((continuous_im.tendsto (Es.k x:ℂ)).mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds (show (Es.k x:ℂ).im<ε by simpa using hε))] with z hz hzε
      exact ⟨hz.1,hzε⟩
    exact hE.mono (fun z hz=>hHm' hz)
  have hF:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝[S B₀.h] (b x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨bL x,eventually_mem_nhdsWithin.mono Fm⟩
  have hEt:∀y:ℝ,Tendsto Et.T (𝓝[S B₀.h] (y:ℂ)) (𝓝[S B.h] (Et.k y:ℂ)):=fun y=>
    tendsto_nhdsWithin_iff.mpr ⟨Et.low y,eventually_mem_nhdsWithin.mono Et.m⟩
  refine ⟨ε,hε,hεA,μ,hμc,hμm,hμs,hμp,L,hLd,hLm,hLe,hLper,fun x=>?_⟩
  obtain ⟨y,hy⟩:=Es.ks x
  have h:= (hEt (b y)).comp ((hF y).comp (hAll y))
  change Tendsto L (𝓝[S A.h] (Es.k y:ℂ)) (𝓝[S B.h] (Et.k (b y):ℂ)) at h
  rwa[←hμEq y,hy] at h

theorem actual_cellsystem_petal_uniform_ordinary_return {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d){X W:Set ℂ}{H:ℝ}
    (L:LittleReturn d c n)(R:ReturnGeom L)(N:CellSystem hd c H L X)
    (i:Fin n)(hW:IsOpen W)
    (hWQ:((criticalIter d c)^[i.val+1] '' littleFill L)⊆W)
    (A:RingCoordinates W ((criticalIter d c)^[i.val+1] '' littleFill L)):
    let f:=(criticalIter d c)^[n]
    ∃ε:ℝ,0<ε∧ε≤A.h∧∃g:ℝ→ℝ,Continuous g∧StrictMono g∧Surjective g∧
      (∀x,g (x+1)=g x+(d:ℝ))∧∃T:ℂ→ℂ,
      DifferentiableOn ℂ T (S ε)∧MapsTo T (S ε) (S A.h)∧
      (∀z∈S ε,A.P (T z)=f (A.P z))∧
      (∀z∈S ε,T (z+1)=T z+(d:ℂ))∧
      ∀x:ℝ,Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (g x:ℂ)):=by
  intro f
  obtain ⟨I,hQc,hQp,hQf,hQn,ha,hReg,hCard⟩:=
    actual_cellsystem_petal_return_collar hd hn hc L R N i hW hW hWQ hWQ
  obtain ⟨A₀⟩:=actual_ring_coordinates_exists I.openU I.simplyU I.boundedU hQc hQp hQf hQn I.containsK
  obtain ⟨B₀⟩:=actual_ring_coordinates_exists I.openV I.simplyV I.boundedV hQc hQp hQf hQn I.containsL
  obtain ⟨Ret⟩:=actual_inverse_collar_wave_return hd I hQc hQc A₀ B₀ (by omega:0<d) ha hReg hCard
  obtain ⟨Es⟩:=actual_same_hole_ambient_transport A₀ A I.subU
  obtain ⟨Et⟩:=actual_same_hole_ambient_transport B₀ A I.subV
  exact actual_global_ordinary_uniform_low_return I.openU I.containsK A₀ A B₀ A Es Et
    Ret.Fd Ret.Fm Ret.Fe (by omega:0<d) Ret.νc Ret.νm Ret.νp Ret.νL Ret.Fp

end GeneralMultibrot.ActualNormalizedFilledEnd
