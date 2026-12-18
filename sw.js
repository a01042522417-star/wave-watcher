// 앱 설치용 최소 서비스워커: 페이지 껍데기만 저장, 가격은 항상 실시간으로 받음
const CACHE = 'wave-v1';
self.addEventListener('install', e => { e.waitUntil(caches.open(CACHE).then(c => c.addAll(['./', 'index.html', 'manifest.json', 'icon-192.png']))); self.skipWaiting() });
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (u.origin !== location.origin) return;            // 거래소 데이터는 건드리지 않음
  e.respondWith(fetch(e.request).then(r => { const cp = r.clone(); caches.open(CACHE).then(c => c.put(e.request, cp)); return r }).catch(() => caches.match(e.request)));
});
