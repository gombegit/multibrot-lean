/-
Private general-degree Multibrot. Narrow independent assembly of the
actual proper physical canonical class slide from compact-square
properness and the genuine lower/upper marked annular boundaries.
-/
module
public import GeneralMultibrot.ActualOpenSquareProperCore
public import GeneralMultibrot.CanonicalProperIdealSlides
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualOpenSquareProperCore
noncomputable section
namespace GeneralMultibrot.CanonicalActualProperClassHomotopySplit
set_option maxHeartbeats 1000000

theorem actual_same_arc_proper_physical_homotopy_split {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)
    (hKY:∀i,Disjoint (K i) Y)(a:Arc P h)
    (α β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃ F:I×J→Y,IsProperMap F∧(∀t:J,(F (0,t):ℂ)=P a.e (α.path ⟨t.1,t.2.1.le,t.2.2.le⟩))∧
      ∀t:J,(F (1,t):ℂ)=P a.e (β.path ⟨t.1,t.2.1.le,t.2.2.le⟩):=by
  obtain ⟨l,r,_,hJ⟩:=HS.Jv_Ioo a.L a.N
  have hJC:Convex ℝ a.J:=by rw [Arc.J,hJ];exact convex_Ioo _ _
  obtain ⟨H,hH0,hH1,hHi,hHlo,hHhi⟩:=proper_ideal_slide_homotopy convex_univ hJC α β
  let p:I×I→ℂ:=P a.e∘H
  have hm:MapsTo H E (S (h a.e)):=fun q hq=>hHi q.1 q.2 hq
  have hc:ContinuousOn p E:=(HS.af a.e).diff.continuousOn.comp H.continuous.continuousOn hm
  have hpm:MapsTo p E Y:=(HS.af a.e).maps.comp hm
  have hAvoid:∀B:Set ℂ,IsCompact B→B⊆Y→∀q∉E,∀ᶠ w in 𝓝 q,w∈E→p w∉B:=by
    intro B hBc hBY q hqE
    have hN(j:ι):Bᶜ∈𝓝ˢ (K j):=hBc.isClosed.isOpen_compl.mem_nhdsSet.mpr
      (fun z hz hzB=>disjoint_left.mp (hKY j) hz (hBY hzB))
    have hEnd:q.2=0∨q.2=1:=by
      rcases eq_or_lt_of_le q.2.2.1 with he|hp
      · exact Or.inl (Subtype.ext he.symm)
      rcases eq_or_lt_of_le q.2.2.2 with he|hp'
      · exact Or.inr (Subtype.ext he)
      exact False.elim (hqE ⟨hp,hp'⟩)
    rcases hEnd with h0|h1
    · obtain ⟨ε,hε,hLow⟩:=(HS.af a.e).low Bᶜ (hN a.e)
      have hqIm:(H q).im=0:=by rw [show q=(q.1,0) from Prod.ext rfl h0];exact (hHlo _).2
      have hNear:∀ᶠ w in 𝓝 q,(H w).im<ε:=(continuous_im.comp H.continuous).continuousAt.tendsto.eventually
        (gt_mem_nhds (by change (H q).im<ε;rw [hqIm];exact hε))
      exact hNear.mono (fun w hw hwE=>hLow _ (hm hwE) hw)
    · obtain ⟨ε,hε,hLow⟩:=(HS.af a.f).low Bᶜ (hN a.f)
      have hqIm:(H q).im=h a.e:=by rw [show q=(q.1,1) from Prod.ext rfl h1];exact (hHhi _).2
      have hqJ:(H q).re∈a.J:=by rw [show q=(q.1,1) from Prod.ext rfl h1];exact (hHhi _).1
      obtain ⟨_,_,_,_,C⟩:=HS.cf a.L a.N
      obtain ⟨y,hy⟩:=C.lim_up a.L.m hqJ
      have hqRep:H q=((H q).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [hqIm]
      rw [←hqRep] at hy
      have hNear:∀ᶠ z in 𝓝[S (h a.e)] (H q),(a.T z).im<ε:=
        (continuous_im.tendsto _).comp hy |>.eventually (gt_mem_nhds (by simpa using hε))
      have hPre:∀ᶠ w in 𝓝 q,H w∈S (h a.e)→(a.T (H w)).im<ε:=
        H.continuous.continuousAt.tendsto.eventually (eventually_nhdsWithin_iff.mp hNear)
      refine hPre.mono (fun w hw hwE=>?_)
      have hwS:H w∈S (h a.e):=hm hwE
      have hNo:P a.f (a.T (H w))∉B:=hLow _ (a.L.m hwS) (hw hwS)
      rw [a.L.c _ hwS] at hNo
      exact hNo
  obtain ⟨F,hF,hFr⟩:=actual_open_square_compact_avoidance hc hpm hAvoid
  refine ⟨F,hF,?_,?_⟩
  · intro t;rw [hFr];change P a.e (H (0,⟨t.1,t.2.1.le,t.2.2.le⟩))=_;rw [hH0]
  · intro t;rw [hFr];change P a.e (H (1,⟨t.1,t.2.1.le,t.2.2.le⟩))=_;rw [hH1]

end GeneralMultibrot.CanonicalActualProperClassHomotopySplit
