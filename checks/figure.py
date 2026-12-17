"""Generate the schematic, using only ReportLab. No fitted critical input."""
from math import sqrt, pi, asin
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as H

C = Canvas("arc-geometry.pdf",pagesize=(490,181),invariant=True)
C.setTitle("Schematic of the contact arc and the return coordinate")
ink="#142E42"
gray="#596E7F"
pale="#C7D3D7"
accent="#007365"
hot="#AC481D"
def line(x,y,a,b,color=gray,w=.8,dash=False):
    C.setLineWidth(w)
    C.setStrokeColor(H(color))
    C.setDash([3,3] if dash else [])
    C.line(x,y,a,b)

def label(x,y,s,size=10,color=ink,bold=False,center=False):
    C.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    C.setFillColor(H(color))
    (C.drawCentredString if center else C.drawString)(x,y,s)

def dot(x,y,color):
    C.setFillColor(H(color))
    C.circle(x,y,3.2,stroke=0,fill=1)

C.setFillColor(H("#F3F7F7"))
C.roundRect(0,0,490,181,5,fill=1,stroke=0)
line(219,14,219,167,pale)
label(15,159,"A   /   Unit circle",12,bold=True)
label(236,159,"B   /   Return coordinate",12,bold=True)
x0,y0,r=39,29,106
t=.59  # purely illustrative
v=sqrt(1-t*t)
xp=x0+r*t
yp=y0+r*v
line(x0,y0,x0+r+25,y0)
line(x0,y0,x0,y0+r+9)
line(xp,y0,xp,yp,gray,.6,True)
C.setDash([])
C.setStrokeColor(H(pale))
C.setLineWidth(2.2)
C.arc(x0-r,y0-r,x0+r,y0+r,0,90)
C.setStrokeColor(H(accent))
C.setLineWidth(3.2)
C.arc(x0-r,y0-r,x0+r,y0+r,90, -asin(t)*180/pi)
dot(xp,yp,hot)
label(13,135,"y",11)
label(178,26,"x",11)
label(x0,13,"0",center=True)
label(xp,13,"b*",color=hot,bold=True,center=True)
label(x0+r,13,"1",center=True)
label(117,121,"endpoint",10,hot)
label(10,110,"1",9,gray)
label(48,80,"contact",10,accent,True)
label(48,67,"arc",10,accent,True)
x0=258
l=208
xp=x0+l*t
line(x0,y0,x0+l+3,y0)
line(x0,y0,x0,y0+r+5)
line(x0,y0+r,x0+l,y0+r,pale,.6,True)
line(x0+l,y0,x0+l,y0+r,pale,.6,True)
line(x0,y0,xp,y0,accent,3.2)
C.setLineWidth(2.4)
C.setStrokeColor(H(hot))
C.setDash([])
C.bezier(xp,y0,xp+18,y0+5,x0+l-21,y0+47,x0+l,y0+r)
dot(xp,y0,hot)
label(x0,13,"0",center=True)
label(xp,13,"b*",color=hot,bold=True,center=True)
label(x0+l,13,"1",center=True)
label(x0-15,y0+r-3,"1",10,gray)
label(x0+7,113,"inverse susceptibility",10,ink)
label(x0+7,97,"on the full contact curve",10,ink)
label(x0+12,43,"zero return",10,accent,True)
label(xp-4,73,"positive",10,hot,True)
label(x0+l+9,27,"b",10)
C.showPage()
C.save()
